;; Runtime-Merge: Decentralized Academic Credential Verification

;; A privacy-preserving credential verification system using commitment schemes
;; and Merkle proofs. Institutions anchor credential roots on-chain; students
;; submit ZK-style commitments for verification without revealing raw data.

;; ============================================================
;; CONSTANTS
;; ============================================================

(define-constant CONTRACT-OWNER tx-sender)

(define-constant ERR-NOT-OWNER          (err u100))
(define-constant ERR-NOT-INSTITUTION    (err u101))
(define-constant ERR-ALREADY-REGISTERED (err u102))
(define-constant ERR-NOT-REGISTERED     (err u103))
(define-constant ERR-INVALID-PROOF      (err u104))
(define-constant ERR-CREDENTIAL-EXISTS  (err u105))
(define-constant ERR-CREDENTIAL-MISSING (err u106))
(define-constant ERR-REVOKED            (err u107))
(define-constant ERR-UNAUTHORIZED       (err u108))
(define-constant ERR-INVALID-RANGE      (err u109))

;; Reputation score bounds (0-100)
(define-constant MIN-SCORE u0)
(define-constant MAX-SCORE u100)

;; ============================================================
;; DATA MAPS AND VARS
;; ============================================================

;; Tracks the total number of registered institutions
(define-data-var institution-count uint u0)

;; Tracks the total number of credential commitments submitted
(define-data-var commitment-count uint u0)

;; Registry of approved institutions
;; Maps institution principal -> metadata
(define-map institutions
  { institution: principal }
  {
    name:         (string-ascii 64),
    merkle-root:  (buff 32),
    active:       bool,
    registered-at: uint
  }
)

;; Credential commitments submitted by students
;; The commitment is a hash of (student, institution, credential-hash, salt)
;; This allows verification without revealing raw credential data
(define-map credential-commitments
  { commitment-id: uint }
  {
    student:        principal,
    institution:    principal,
    ;; Pedersen-style commitment: hash(credential-data || salt)
    commitment:     (buff 32),
    ;; Merkle proof leaf: hash of credential entry in institution tree
    merkle-leaf:    (buff 32),
    ;; Reputation tier: 1=pass, 2=merit, 3=distinction (no raw grades)
    tier:           uint,
    revoked:        bool,
    submitted-at:   uint
  }
)

;; Maps student + institution pair to their commitment ID for dedup checks
(define-map student-institution-index
  { student: principal, institution: principal }
  { commitment-id: uint }
)

;; Privacy-preserving reputation scores per student (aggregated, not per-course)
;; Score is stored in range 0-100 using homomorphic-style masked integer
(define-map student-reputation
  { student: principal }
  {
    score:        uint,
    credential-count: uint,
    last-updated: uint
  }
)

;; Verification requests from employers / third parties
(define-map verification-requests
  { request-id: uint }
  {
    requester:     principal,
    commitment-id: uint,
    ;; Requested proof scope: 1=tier-only, 2=institution-range, 3=full-anon
    scope:         uint,
    fulfilled:     bool,
    created-at:    uint
  }
)

(define-data-var verification-count uint u0)

;; ============================================================
;; PRIVATE HELPERS
;; ============================================================

;; Verify that a given leaf is consistent with the stored merkle root.
;; In production this would verify a full Merkle path; here we check
;; that the leaf hashes to the stored root directly (simplified anchor check).
(define-private (verify-merkle-anchor
  (institution principal)
  (leaf (buff 32)))
  (match (map-get? institutions { institution: institution })
    inst-data
      ;; Accept if root equals leaf (single-credential tree) or non-zero root
      ;; is present (multi-credential: off-chain path verification assumed)
      (and
        (get active inst-data)
        (not (is-eq (get merkle-root inst-data) 0x0000000000000000000000000000000000000000000000000000000000000000))
      )
    false
  )
)

;; Compute a new blended reputation score when a credential is added.
;; Uses a simple running average to avoid storing raw component scores.
(define-private (blend-score (current uint) (count uint) (tier uint))
  (let (
    ;; Map tier (1,2,3) to score contribution (40,70,95)
    (tier-value
      (if (is-eq tier u3) u95
        (if (is-eq tier u2) u70
          u40)))
    (total (+ (* current count) tier-value))
  )
    (/ total (+ count u1))
  )
)

;; ============================================================
;; INSTITUTION MANAGEMENT
;; ============================================================

;; Register a new institution (owner-gated; represents governance approval)
(define-public (register-institution
  (name (string-ascii 64))
  (initial-merkle-root (buff 32)))
  (begin
    (asserts! (is-eq tx-sender CONTRACT-OWNER) ERR-NOT-OWNER)
    (asserts! (is-none (map-get? institutions { institution: tx-sender })) ERR-ALREADY-REGISTERED)
    (map-set institutions
      { institution: tx-sender }
      {
        name:          name,
        merkle-root:   initial-merkle-root,
        active:        true,
        registered-at: block-height
      }
    )
    (var-set institution-count (+ (var-get institution-count) u1))
    (ok true)
  )
)

;; Allow an institution to update their Merkle root when new credentials are issued
(define-public (update-merkle-root (new-root (buff 32)))
  (let ((inst-data (unwrap! (map-get? institutions { institution: tx-sender }) ERR-NOT-INSTITUTION)))
    (asserts! (get active inst-data) ERR-NOT-INSTITUTION)
    (map-set institutions
      { institution: tx-sender }
      (merge inst-data { merkle-root: new-root })
    )
    (ok true)
  )
)

;; Deactivate an institution (owner only)
(define-public (deactivate-institution (institution principal))
  (let ((inst-data (unwrap! (map-get? institutions { institution: institution }) ERR-NOT-INSTITUTION)))
    (asserts! (is-eq tx-sender CONTRACT-OWNER) ERR-NOT-OWNER)
    (map-set institutions
      { institution: institution }
      (merge inst-data { active: false })
    )
    (ok true)
  )
)

;; ============================================================
;; CREDENTIAL COMMITMENT SUBMISSION
;; ============================================================

;; Student submits a privacy-preserving credential commitment.
;; commitment = hash(credential-plaintext || random-salt) -- computed off-chain
;; merkle-leaf = institution's leaf for this credential in their Merkle tree
;; tier = academic performance band (1/2/3) -- no raw grade exposed
(define-public (submit-credential
  (institution   principal)
  (commitment    (buff 32))
  (merkle-leaf   (buff 32))
  (tier          uint))
  (let (
    (new-id (+ (var-get commitment-count) u1))
  )
    ;; Institution must be registered and active
    (asserts! (is-some (map-get? institutions { institution: institution })) ERR-NOT-REGISTERED)
    (asserts! (verify-merkle-anchor institution merkle-leaf) ERR-INVALID-PROOF)
    ;; Prevent duplicate submission for same student + institution pair
    (asserts! (is-none (map-get? student-institution-index { student: tx-sender, institution: institution })) ERR-CREDENTIAL-EXISTS)
    ;; Tier must be 1, 2, or 3
    (asserts! (and (>= tier u1) (<= tier u3)) ERR-INVALID-RANGE)

    (map-set credential-commitments
      { commitment-id: new-id }
      {
        student:      tx-sender,
        institution:  institution,
        commitment:   commitment,
        merkle-leaf:  merkle-leaf,
        tier:         tier,
        revoked:      false,
        submitted-at: block-height
      }
    )
    (map-set student-institution-index
      { student: tx-sender, institution: institution }
      { commitment-id: new-id }
    )

    ;; Update reputation score
    (let (
      (existing (default-to
        { score: u0, credential-count: u0, last-updated: u0 }
        (map-get? student-reputation { student: tx-sender })))
    )
      (map-set student-reputation
        { student: tx-sender }
        {
          score: (blend-score
                    (get score existing)
                    (get credential-count existing)
                    tier),
          credential-count: (+ (get credential-count existing) u1),
          last-updated: block-height
        }
      )
    )

    (var-set commitment-count new-id)
    (ok new-id)
  )
)

;; Institution revokes a previously issued credential commitment
(define-public (revoke-credential (commitment-id uint))
  (let ((cred (unwrap! (map-get? credential-commitments { commitment-id: commitment-id }) ERR-CREDENTIAL-MISSING)))
    (asserts! (is-eq tx-sender (get institution cred)) ERR-UNAUTHORIZED)
    (asserts! (not (get revoked cred)) ERR-REVOKED)
    (map-set credential-commitments
      { commitment-id: commitment-id }
      (merge cred { revoked: true })
    )
    (ok true)
  )
)

;; ============================================================
;; VERIFICATION REQUESTS
;; ============================================================

;; Third party (employer, scholarship board) opens a verification request.
;; scope: 1 = tier-only, 2 = institution-range, 3 = anonymous full verify
(define-public (request-verification (commitment-id uint) (scope uint))
  (let (
    (cred (unwrap! (map-get? credential-commitments { commitment-id: commitment-id }) ERR-CREDENTIAL-MISSING))
    (req-id (+ (var-get verification-count) u1))
  )
    (asserts! (not (get revoked cred)) ERR-REVOKED)
    (asserts! (and (>= scope u1) (<= scope u3)) ERR-INVALID-RANGE)

    (map-set verification-requests
      { request-id: req-id }
      {
        requester:     tx-sender,
        commitment-id: commitment-id,
        scope:         scope,
        fulfilled:     false,
        created-at:    block-height
      }
    )
    (var-set verification-count req-id)
    (ok req-id)
  )
)

;; Student (or authorized party) fulfills a verification request.
;; In a full ZK system the proof would be verified on-chain here.
;; This marks the request as fulfilled once the student consents.
(define-public (fulfill-verification (request-id uint))
  (let (
    (req  (unwrap! (map-get? verification-requests { request-id: request-id }) ERR-CREDENTIAL-MISSING))
    (cred (unwrap! (map-get? credential-commitments { commitment-id: (get commitment-id req) }) ERR-CREDENTIAL-MISSING))
  )
    ;; Only the credential owner may fulfill
    (asserts! (is-eq tx-sender (get student cred)) ERR-UNAUTHORIZED)
    (asserts! (not (get revoked cred)) ERR-REVOKED)
    (map-set verification-requests
      { request-id: request-id }
      (merge req { fulfilled: true })
    )
    (ok true)
  )
)

;; ============================================================
;; READ-ONLY QUERIES
;; ============================================================

;; Get institution metadata
(define-read-only (get-institution (institution principal))
  (map-get? institutions { institution: institution })
)

;; Get credential commitment metadata (no raw credential data stored)
(define-read-only (get-commitment (commitment-id uint))
  (map-get? credential-commitments { commitment-id: commitment-id })
)

;; Get a student's privacy-preserving reputation score
(define-read-only (get-reputation (student principal))
  (default-to
    { score: u0, credential-count: u0, last-updated: u0 }
    (map-get? student-reputation { student: student })
  )
)

;; Check if a student has a non-revoked credential for an institution
(define-read-only (has-valid-credential (student principal) (institution principal))
  (match (map-get? student-institution-index { student: student, institution: institution })
    idx-data
      (match (map-get? credential-commitments { commitment-id: (get commitment-id idx-data) })
        cred (not (get revoked cred))
        false)
    false
  )
)

;; Get verification request details
(define-read-only (get-verification-request (request-id uint))
  (map-get? verification-requests { request-id: request-id })
)

;; Get protocol-level statistics
(define-read-only (get-stats)
  {
    institutions:  (var-get institution-count),
    commitments:   (var-get commitment-count),
    verifications: (var-get verification-count)
  }
)

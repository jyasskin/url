import URL.Proofs.Invariants

/-!
# ASCII Preservation Proofs for Generated Serializers

Proves that the WHATWG host, path, and URL serializers generated into `URL.Spec.Generated`
(`ipv4Serializer`, `ipv6Serializer`, `hostSerializer`, `urlPathSerializer`, `urlSerializer`)
always emit pure ASCII strings on invariant-satisfying inputs.
-/

namespace URL

private theorem isASCIIString_append {a b : String}
    (ha : isASCIIString a = true) (hb : isASCIIString b = true) :
    isASCIIString (a ++ b) = true := by
  simp only [isASCIIString] at ha hb ⊢
  rw [String.toList_append, List.all_append, ha, hb]
  rfl

private theorem isASCIIDigit_isASCII {c : Char} (h : isASCIIDigit c = true) :
    isASCII c = true := by
  simp only [isASCIIDigit, isASCII, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  omega

private theorem isASCIIHexDigit_isASCII {c : Char} (h : isASCIIHexDigit c = true) :
    isASCII c = true := by
  simp only [isASCIIHexDigit, isASCIIDigit, isASCII, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h ⊢
  omega

private theorem natToDec_isASCII (n : Nat) : isASCIIString (natToDec n) = true := by
  have hp := (natToDecList_props n).2.1
  simp only [isASCIIString, natToDec, String.toList_ofList, List.all_eq_true] at hp ⊢
  exact fun c hc => isASCIIDigit_isASCII (hp c hc)

private theorem natToLowerHex_isASCII (n : Nat) : isASCIIString (natToLowerHex n) = true := by
  have hp := (natToLowerHexList_props n).2.1
  simp only [isASCIIString, natToLowerHex, String.toList_ofList, List.all_eq_true] at hp ⊢
  exact fun c hc => isASCIIHexDigit_isASCII (hp c hc)

theorem ipv4Serializer_isASCII (n : UInt32) :
    isASCIIString (ipv4Serializer n) = true := by
  unfold ipv4Serializer
  exact isASCIIString_append
    (isASCIIString_append
      (isASCIIString_append
        (isASCIIString_append
          (isASCIIString_append
            (isASCIIString_append (natToDec_isASCII _) (by decide))
            (natToDec_isASCII _))
          (by decide))
        (natToDec_isASCII _))
      (by decide))
    (natToDec_isASCII _)

private theorem ipv6SerializerAux_isASCII (pieces : List UInt16) (idx : Nat)
    (compress : Option Nat) (ignore0 : Bool) :
    isASCIIString (ipv6SerializerAux pieces idx compress ignore0) = true := by
  induction pieces generalizing idx ignore0 with
  | nil => simp [ipv6SerializerAux]; decide
  | cons p ps ih =>
      unfold ipv6SerializerAux
      split
      · exact ih (idx + 1) true
      · split
        · refine isASCIIString_append ?_ (ih (idx + 1) true)
          cases (idx == 0) <;> decide
        · refine isASCIIString_append (isASCIIString_append (natToLowerHex_isASCII _) ?_) (ih (idx + 1) false)
          cases (idx != 7) <;> decide

theorem ipv6Serializer_isASCII (pieces : List UInt16) :
    isASCIIString (ipv6Serializer pieces) = true :=
  ipv6SerializerAux_isASCII pieces 0 (compressIndex pieces) false

theorem hostSerializer_isASCII_of (h : Host) (hinv : HostInvariant h)
    (hdom : ∀ d, h = .domain d → isASCIIString d = true) :
    isASCIIString (hostSerializer h) = true := by
  cases h with
  | domain d => exact hdom d rfl
  | ipv4 a => exact ipv4Serializer_isASCII a
  | ipv6 ps =>
      exact isASCIIString_append (isASCIIString_append (by decide) (ipv6Serializer_isASCII ps)) (by decide)
  | «opaque» v => exact hinv.2.1
  | empty => decide

private theorem isASCIIString_join_aux (acc : String) (ss : List String)
    (hacc : isASCIIString acc = true) (hss : ∀ s ∈ ss, isASCIIString s = true) :
    isASCIIString (ss.foldl (· ++ ·) acc) = true := by
  induction ss generalizing acc with
  | nil => exact hacc
  | cons s rest ih =>
      simp only [List.foldl_cons]
      exact ih _ (isASCIIString_append hacc (hss s List.mem_cons_self))
        (fun s' hs' => hss s' (List.mem_cons_of_mem _ hs'))

theorem urlPathSerializer_isASCII (u : URLRecord) (hinv : URLInvariant u) :
    isASCIIString (urlPathSerializer u.path) = true := by
  have hp := hinv.path_valid
  unfold urlPathSerializer ValidPathForURL at *
  cases hpath : u.path with
  | «opaque» op =>
      simp only [hpath] at hp
      exact hp.2.1
  | list segs =>
      simp only [hpath] at hp
      unfold String.join
      apply isASCIIString_join_aux "" _ (by decide)
      intro seg hseg
      rw [List.mem_map] at hseg
      rcases hseg with ⟨s, hs, rfl⟩
      exact isASCIIString_append (by decide) (hp s hs)

private theorem isURLSchemeString_isASCII (s : String) (h : isURLSchemeString s = true) :
    isASCIIString s = true := by
  cases hcs : s.toList with
  | nil => simp [isURLSchemeString, hcs] at h
  | cons c0 rest =>
      simp only [isURLSchemeString, hcs, Bool.and_eq_true, List.all_eq_true] at h
      simp only [isASCIIString, hcs, List.all_cons, List.all_eq_true, Bool.and_eq_true]
      refine ⟨?_, fun c hc => ?_⟩
      · have hc0 := h.1
        simp only [isASCIIAlpha, isASCIIUpperAlpha, isASCIILowerAlpha, isASCII, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq] at hc0 ⊢
        omega
      · have hch := h.2 c hc
        simp only [isASCIIAlnum, isASCIIAlpha, isASCIIUpperAlpha, isASCIILowerAlpha, isASCIIDigit,
          Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hch
        rcases hch with ((((h1 | h1) | h1) | rfl) | rfl) | rfl <;>
          simp only [isASCII, decide_eq_true_eq] <;> first | decide | omega

private def urlSerializerAuth (u : URLRecord) : String :=
  let s0 := u.scheme ++ ":"
  match u.host with
  | none => s0
  | some h =>
      let auth := s0 ++ "//"
      let creds := if u.includesCredentials then
        let pw := if u.password != "" then ":" ++ u.password else ""
        u.username ++ pw ++ "@"
      else ""
      let portStr := match u.port with | none => "" | some p => ":" ++ natToDec p.toNat
      auth ++ creds ++ hostSerializer h ++ portStr

private theorem urlSerializerAuthority_isASCII (u : URLRecord) (hinv : URLInvariant u)
    (hdom : ∀ d, u.host = some (.domain d) → isASCIIString d = true) :
    isASCIIString (urlSerializerAuth u) = true := by
  unfold urlSerializerAuth
  have hcol : isASCIIString ":" = true := by decide
  have hsl : isASCIIString "//" = true := by decide
  have hat : isASCIIString "@" = true := by decide
  have hsch := isURLSchemeString_isASCII u.scheme hinv.scheme_valid.1
  have hs0 : isASCIIString (u.scheme ++ ":") = true := isASCIIString_append hsch hcol
  cases hhost : u.host with
  | none => exact hs0
  | some h =>
      dsimp only
      have hhi : HostInvariant h := validSchemeHost_hostInvariant (hhost ▸ hinv.host_valid)
      have hhs : isASCIIString (hostSerializer h) = true :=
        hostSerializer_isASCII_of h hhi (fun d hd => hdom d (by rw [hhost, hd]))
      have hauth : isASCIIString ((u.scheme ++ ":") ++ "//") = true := isASCIIString_append hs0 hsl
      have hcreds : isASCIIString (if u.includesCredentials then
            u.username ++ (if u.password != "" then ":" ++ u.password else "") ++ "@"
          else "") = true := by
        split
        · refine isASCIIString_append (isASCIIString_append hinv.username_ascii ?_) hat
          split
          · exact isASCIIString_append hcol hinv.password_ascii
          · decide
        · decide
      have hport : isASCIIString (match u.port with | none => "" | some p => ":" ++ natToDec p.toNat) = true := by
        cases u.port with
        | none => decide
        | some p => exact isASCIIString_append hcol (natToDec_isASCII p.toNat)
      exact isASCIIString_append
        (isASCIIString_append (isASCIIString_append hauth hcreds) hhs) hport

theorem urlSerializer_isASCII (u : URLRecord) (hinv : URLInvariant u)
    (hdom : ∀ d, u.host = some (.domain d) → isASCIIString d = true)
    (excludeFragment : Bool := false) :
    isASCIIString (urlSerializer u excludeFragment) = true := by
  have hdot : isASCIIString "/." = true := by decide
  have hqm : isASCIIString "?" = true := by decide
  have hhash : isASCIIString "#" = true := by decide
  let s1 := urlSerializerAuth u
  have hs1 : isASCIIString s1 = true := urlSerializerAuthority_isASCII u hinv hdom
  let s2 := match u.host, u.path with
    | none, .list (s :: _ :: _) => if s == "" then s1 ++ "/." else s1
    | _, _ => s1
  have hs2 : isASCIIString s2 = true := by
    dsimp only [s2]
    cases hhost : u.host with
    | some _ => exact hs1
    | none =>
        cases hpath : u.path with
        | «opaque» _ => exact hs1
        | list segs =>
            cases segs with
            | nil => exact hs1
            | cons s rest =>
                cases rest with
                | nil => exact hs1
                | cons _ _ =>
                    dsimp only
                    split
                    · exact isASCIIString_append hs1 hdot
                    · exact hs1
  let s3 := s2 ++ urlPathSerializer u.path
  have hs3 : isASCIIString s3 = true := isASCIIString_append hs2 (urlPathSerializer_isASCII u hinv)
  let s4 := match u.query with | none => s3 | some q => s3 ++ "?" ++ q
  have hs4 : isASCIIString s4 = true := by
    dsimp only [s4]
    cases hq : u.query with
    | none => exact hs3
    | some q => exact isASCIIString_append (isASCIIString_append hs3 hqm) (hinv.query_ascii q hq)
  change isASCIIString
    (if !excludeFragment then
      match u.fragment with | none => s4 | some f => s4 ++ "#" ++ f
    else s4) = true
  split
  · cases hf : u.fragment with
    | none => exact hs4
    | some f => exact isASCIIString_append (isASCIIString_append hs4 hhash) (hinv.fragment_ascii f hf)
  · exact hs4

end URL

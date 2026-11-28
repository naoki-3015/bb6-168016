(* ================================================================= *)
(* Phase 64: CASCADE64 segments CASCADE64bm. *)
(* ================================================================= *)

Require Import List Bool Arith Lia ZArith.
Import ListNotations.
Require Import TM Sections Mirror TokenPass Recoord Era Esc Dev
               Grind Grind2 Grind3 Grind4 Grind5 Grind6 Grind7 Grind8
               Grind9 Grind10 Grind11 Grind12 Grind13 Grind14 Grind15
               Grind16 Grind17 Grind18 Grind19 Grind20 Grind21 Grind22
               Grind23 Grind24 Grind25 Grind26 Grind26a Grind26b
               Grind26c Grind26d Grind26e Grind26f Grind26g Grind27a
               Grind27b Grind27c Grind27d Grind27e Grind27f Grind27g
               Grind32e2 Grind32e34 Grind32e55 Grind32m1 Grind32m2 Grind32g31.

(* Section equality: componentwise, arithmetic leaves by lia.      *)
Ltac sec_eq :=
  repeat (first [ solve [reflexivity] | solve [lia] | f_equal ]).

(* Closed-numeral arithmetic: literals >= 7426 are parsed as       *)
(* Nat.of_num_uint atoms, which lia cannot relate to variables;    *)
(* for purely closed <= goals the boolean check decides them.      *)
Ltac closearith :=
  first [ lia
        | cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc];
          try (rewrite !Nat.tail_mul_spec); nia ].

Lemma CASCADE64bm : forall w,
  hsteps (HB [312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 2299338 1 3729261 ((6154311, 2) :: (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)
         (HB [2299338; 312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 3729260 1 6154310 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
Proof.
  intro w.
  (* step 2189: sTUP *)
  apply (hsteps_trans _ (HC [312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 2299338 3729260 2 ((6154309, 2) :: (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X229.
    rewrite NUM64X230.
    apply (sTUP [312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 2299338 3729261 6154311 2 ((1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 2190: hGRIND_even 1864628 *)
  apply (hsteps_trans _ (HB [312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 2299337 1 3729260 ((2, 2) :: (6154309, 2) :: (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X231.
    rewrite NUM64X232.
    apply (hGRIND_even 1864628 [312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 2299337 ((6154309, 2) :: (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); [exact P64u2190 | exact P64s2190].
  }
  (* step 2191: P TUP2_1 *)
  apply (hsteps_trans _ (HC [2299338; 312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 3729260 1 2 ((6154307, 2) :: (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X233.
    rewrite NUM64X234.
    rewrite NUM64X235.
    apply (sTUP2_1 [312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 2299337 3729259 6154309 ((1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 2192: P TDN *)
  apply (hsteps_trans _ (HB [2299338; 312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 3729260 1 4 ((6154307, 2) :: (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    apply (sTDN [2299338; 312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 3729260 ((6154307, 2) :: (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
  }
  (* step 2193: sTUP *)
  apply (hsteps_trans _ (HC [2299338; 312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 3729260 3 2 ((6154305, 2) :: (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X236.
    apply (sTUP [2299338; 312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 3729260 4 6154307 2 ((1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 2194: CLEANG_odd 3077151 *)
  rewrite NUM64X237.
  rewrite NUM64X238.
  replace (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) with ((1, 2) :: (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) by sec_eq.
  apply (CLEANG_odd 3077151 [2299338; 312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 3729260 ((1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); exact P64s2194.
Qed.

(* CASCADE64bn: steps 2195-2195 of the CASCADE64 chain. *)

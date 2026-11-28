(* ================================================================= *)
(* Phase 64: CASCADE64 segments CASCADE64cm. *)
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
               Grind32e13 Grind32e6 Grind32e8 Grind32e9 Grind32g46.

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

Lemma CASCADE64cm : forall w,
  hsteps (HB [62734; 13141; 6734; 532; 64; 5] 525874 1 994087 ((893590, 2) :: (1, 1) :: repeat (1, 2) 4911636 ++ (3270554, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)
         (HB [994087; 525874; 62734; 13141; 6734; 532; 64; 5] 893589 1 3 (repeat (1, 2) 4911636 ++ (3270554, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
Proof.
  intro w.
  (* step 3049: sTUP *)
  apply (hsteps_trans _ (HC [62734; 13141; 6734; 532; 64; 5] 525874 994086 2 ((893588, 2) :: (1, 1) :: repeat (1, 2) 4911636 ++ (3270554, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X335.
    rewrite NUM64X336.
    apply (sTUP [62734; 13141; 6734; 532; 64; 5] 525874 994087 893590 2 ((1, 1) :: repeat (1, 2) 4911636 ++ (3270554, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 3050: hGRIND_even 497041 *)
  apply (hsteps_trans _ (HB [62734; 13141; 6734; 532; 64; 5] 525873 1 994086 ((2, 2) :: (893588, 2) :: (1, 1) :: repeat (1, 2) 4911636 ++ (3270554, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X337.
    rewrite NUM64X338.
    apply (hGRIND_even 497041 [62734; 13141; 6734; 532; 64; 5] 525873 ((893588, 2) :: (1, 1) :: repeat (1, 2) 4911636 ++ (3270554, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 3051: P TUP2_1 *)
  apply (hsteps_trans _ (HC [525874; 62734; 13141; 6734; 532; 64; 5] 994086 1 2 ((893586, 2) :: (1, 1) :: repeat (1, 2) 4911636 ++ (3270554, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X339.
    rewrite NUM64X340.
    rewrite NUM64X341.
    apply (sTUP2_1 [62734; 13141; 6734; 532; 64; 5] 525873 994085 893588 ((1, 1) :: repeat (1, 2) 4911636 ++ (3270554, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 3052: P TDN *)
  apply (hsteps_trans _ (HB [525874; 62734; 13141; 6734; 532; 64; 5] 994086 1 4 ((893586, 2) :: (1, 1) :: repeat (1, 2) 4911636 ++ (3270554, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    apply (sTDN [525874; 62734; 13141; 6734; 532; 64; 5] 994086 ((893586, 2) :: (1, 1) :: repeat (1, 2) 4911636 ++ (3270554, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
  }
  (* step 3053: sTUP *)
  apply (hsteps_trans _ (HC [525874; 62734; 13141; 6734; 532; 64; 5] 994086 3 2 ((893584, 2) :: (1, 1) :: repeat (1, 2) 4911636 ++ (3270554, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X342.
    apply (sTUP [525874; 62734; 13141; 6734; 532; 64; 5] 994086 4 893586 2 ((1, 1) :: repeat (1, 2) 4911636 ++ (3270554, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 3054: CLEANG_even 446791 *)
  apply (hsteps_trans _ (HB [525874; 62734; 13141; 6734; 532; 64; 5] 994086 1 893588 ((2, 2) :: (1, 1) :: repeat (1, 2) 4911636 ++ (3270554, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X343.
    rewrite NUM64X344.
    apply (CLEANG_even 446791 [525874; 62734; 13141; 6734; 532; 64; 5] 994086 ((1, 1) :: repeat (1, 2) 4911636 ++ (3270554, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 3055: P TRANS2_1 *)
  rewrite NUM64X345.
  rewrite NUM64X346.
  rewrite NUM64X347.
  apply (sTRANS2_1 [525874; 62734; 13141; 6734; 532; 64; 5] 994086 893587 1 (repeat (1, 2) 4911636 ++ (3270554, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
Qed.

(* CASCADE64cn: steps 3056-3056 of the CASCADE64 chain. *)

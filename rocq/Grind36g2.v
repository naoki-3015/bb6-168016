(* ================================================================= *)
(* Phase 68: CASCADE68 segments CASCADE68c. *)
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
               Grind36e1 Grind36e10 Grind36e11 Grind36e13 Grind36e14 Grind36e15 Grind36e34 Grind36e8 Grind36e9 Grind36m1 Grind36g1.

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

Lemma CASCADE68c : forall w,
  hsteps (HB [65401; 9011; 1391; 225; 48; 5] 6364183 1 12594563 ((22878808, 2) :: (1, 1) :: repeat (1, 2) 194603524 ++ (1635630256, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1)
         (HB [12594563; 6364183; 65401; 9011; 1391; 225; 48; 5] 22878807 1 3 (repeat (1, 2) 194603524 ++ (1635630256, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1).
Proof.
  intro w.
  (* step 20: sTUP *)
  apply (hsteps_trans _ (HC [65401; 9011; 1391; 225; 48; 5] 6364183 12594562 2 ((22878806, 2) :: (1, 1) :: repeat (1, 2) 194603524 ++ (1635630256, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1)).
  {
    rewrite NUM68X17.
    rewrite NUM68X18.
    apply (sTUP [65401; 9011; 1391; 225; 48; 5] 6364183 12594563 22878808 2 ((1, 1) :: repeat (1, 2) 194603524 ++ (1635630256, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1); closearith.
  }
  (* step 21: hGRIND_even 6297279 *)
  apply (hsteps_trans _ (HB [65401; 9011; 1391; 225; 48; 5] 6364182 1 12594562 ((2, 2) :: (22878806, 2) :: (1, 1) :: repeat (1, 2) 194603524 ++ (1635630256, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1)).
  {
    rewrite NUM68X19.
    rewrite NUM68X20.
    apply (hGRIND_even 6297279 [65401; 9011; 1391; 225; 48; 5] 6364182 ((22878806, 2) :: (1, 1) :: repeat (1, 2) 194603524 ++ (1635630256, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1); [exact P68u21 | exact P68s21].
  }
  (* step 22: P TUP2_1 *)
  apply (hsteps_trans _ (HC [6364183; 65401; 9011; 1391; 225; 48; 5] 12594562 1 2 ((22878804, 2) :: (1, 1) :: repeat (1, 2) 194603524 ++ (1635630256, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1)).
  {
    rewrite NUM68X21.
    rewrite NUM68X22.
    rewrite NUM68X23.
    apply (sTUP2_1 [65401; 9011; 1391; 225; 48; 5] 6364182 12594561 22878806 ((1, 1) :: repeat (1, 2) 194603524 ++ (1635630256, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1); closearith.
  }
  (* step 23: P TDN *)
  apply (hsteps_trans _ (HB [6364183; 65401; 9011; 1391; 225; 48; 5] 12594562 1 4 ((22878804, 2) :: (1, 1) :: repeat (1, 2) 194603524 ++ (1635630256, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1)).
  {
    apply (sTDN [6364183; 65401; 9011; 1391; 225; 48; 5] 12594562 ((22878804, 2) :: (1, 1) :: repeat (1, 2) 194603524 ++ (1635630256, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1).
  }
  (* step 24: sTUP *)
  apply (hsteps_trans _ (HC [6364183; 65401; 9011; 1391; 225; 48; 5] 12594562 3 2 ((22878802, 2) :: (1, 1) :: repeat (1, 2) 194603524 ++ (1635630256, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1)).
  {
    rewrite NUM68X24.
    apply (sTUP [6364183; 65401; 9011; 1391; 225; 48; 5] 12594562 4 22878804 2 ((1, 1) :: repeat (1, 2) 194603524 ++ (1635630256, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1); closearith.
  }
  (* step 25: CLEANG_even 11439400 *)
  apply (hsteps_trans _ (HB [6364183; 65401; 9011; 1391; 225; 48; 5] 12594562 1 22878806 ((2, 2) :: (1, 1) :: repeat (1, 2) 194603524 ++ (1635630256, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1)).
  {
    rewrite NUM68X25.
    rewrite NUM68X26.
    apply (CLEANG_even 11439400 [6364183; 65401; 9011; 1391; 225; 48; 5] 12594562 ((1, 1) :: repeat (1, 2) 194603524 ++ (1635630256, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1); exact P68s25.
  }
  (* step 26: P TRANS2_1 *)
  rewrite NUM68X27.
  rewrite NUM68X28.
  rewrite NUM68X29.
  apply (sTRANS2_1 [6364183; 65401; 9011; 1391; 225; 48; 5] 12594562 22878805 1 (repeat (1, 2) 194603524 ++ (1635630256, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1); closearith.
Qed.

(* CASCADE68d: steps 27-27 of the CASCADE68 chain. *)

(* ================================================================= *)
(* Phase 65: CASCADE65 segments CASCADE65d and the CASCADE65 assembly. *)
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
               Grind33 Grind33g1 Grind33g2 Grind33s.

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

Lemma CASCADE65d : forall w,
  hsteps (HB [739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 1043013387 1 3 (repeat (1, 2) 2439552174 ++ w) 1)
         (HB [739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 3482565561 1 4879104351 (w) 1).
Proof.
  intro w.
  rewrite S65rd1.
  rewrite S65rd2.
  (* step 17: M pop12 (2439552174,) *)
  apply (pop12 2439552174 [739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 1043013387 3 (w) 1); exact S65rd3.
Qed.

Lemma CASCADE65 : forall w,
  hsteps (HC [1714721272; 335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 0 3 2 (repeat (1, 2) 2439552172 ++ w) 1)
         (HB [739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 3482565561 1 4879104351 (w) 1).
Proof.
  intro w.
  apply (hsteps_trans _ (HB [9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 37351354 1 68161607 (repeat (1, 2) 335853941 ++ (1043013388, 2) :: (1, 1) :: repeat (1, 2) 2439552174 ++ w) 1)).
  { apply (CASCADE65a w). }
  apply (hsteps_trans _ (HB [9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 373205295 1 739869489 ((1043013388, 2) :: (1, 1) :: repeat (1, 2) 2439552174 ++ w) 1)).
  { apply (CASCADE65b w). }
  apply (hsteps_trans _ (HB [739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 1043013387 1 3 (repeat (1, 2) 2439552174 ++ w) 1)).
  { apply (CASCADE65c w). }
  apply (CASCADE65d w).
Qed.

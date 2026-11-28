(* ================================================================= *)
(* Phase 64: CASCADE64 segments CASCADE64cn. *)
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
               Grind32s Grind32g47.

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

Lemma CASCADE64cn : forall w,
  hsteps (HB [994087; 525874; 62734; 13141; 6734; 532; 64; 5] 893589 1 3 (repeat (1, 2) 4911636 ++ (3270554, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)
         (HB [994087; 525874; 62734; 13141; 6734; 532; 64; 5] 5805225 1 9823275 ((3270554, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
Proof.
  intro w.
  rewrite S64rcn1.
  rewrite S64rcn2.
  (* step 3056: M pop12 (4911636,) *)
  apply (pop12 4911636 [994087; 525874; 62734; 13141; 6734; 532; 64; 5] 893589 3 ((3270554, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); exact S64rcn3.
Qed.

(* CASCADE64co: steps 3057-3063 of the CASCADE64 chain. *)

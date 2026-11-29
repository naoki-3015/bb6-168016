(* ================================================================= *)
(* Phase 67: CASCADE67 segments CASCADE67bq. *)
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
               Grind35g43.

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

Lemma CASCADE67bq : forall w,
  hsteps (HB [34016; 12295; 7303; 2245; 1234; 407; 257; 35; 20; 0] 64566 1 53215 (repeat (1, 2) 194080 ++ (2275820, 2) :: (1, 1) :: repeat (1, 2) 5865860 ++ (18329192, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)
         (HB [34016; 12295; 7303; 2245; 1234; 407; 257; 35; 20; 0] 258646 1 441375 ((2275820, 2) :: (1, 1) :: repeat (1, 2) 5865860 ++ (18329192, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
Proof.
  intro w.
  replace 258646 with (64566 + 194080)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 441375 with (53215 + 2 * 194080)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 1923: M pop12 (194080,) *)
  apply (pop12 194080 [34016; 12295; 7303; 2245; 1234; 407; 257; 35; 20; 0] 64566 53215 ((2275820, 2) :: (1, 1) :: repeat (1, 2) 5865860 ++ (18329192, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
Qed.

(* CASCADE67br: steps 1924-1979 of the CASCADE67 chain. *)

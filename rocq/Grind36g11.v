(* ================================================================= *)
(* Phase 68: CASCADE68 segments CASCADE68ab. *)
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
               Grind36g10.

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

Lemma CASCADE68ab : forall w,
  hsteps (HB [75258; 29867; 15473; 4365; 2328; 335; 41; 14; 5] 145528 1 196274 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 573436 ++ (4250657, 2) :: (1, 1) :: repeat (1, 2) 12594563 ++ (192293203, 2) :: (1, 1) :: repeat (1, 2) 389207052 ++ (857216150, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1)
         (HB [75258; 29867; 15473; 4365; 2328; 335; 41; 14; 5] 145529 1 196276 ((1, 1) :: repeat (1, 2) 573436 ++ (4250657, 2) :: (1, 1) :: repeat (1, 2) 12594563 ++ (192293203, 2) :: (1, 1) :: repeat (1, 2) 389207052 ++ (857216150, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1).
Proof.
  intro w.
  replace 145529 with (145528 + 1)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 196276 with (196274 + 2 * 1)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 1175: M pop12 (1,) *)
  apply (pop12 1 [75258; 29867; 15473; 4365; 2328; 335; 41; 14; 5] 145528 196274 ((1, 1) :: repeat (1, 2) 573436 ++ (4250657, 2) :: (1, 1) :: repeat (1, 2) 12594563 ++ (192293203, 2) :: (1, 1) :: repeat (1, 2) 389207052 ++ (857216150, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1); closearith.
Qed.

(* CASCADE68ac: steps 1176-1176 of the CASCADE68 chain. *)

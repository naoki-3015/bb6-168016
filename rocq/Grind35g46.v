(* ================================================================= *)
(* Phase 67: CASCADE67 segments CASCADE67bv. *)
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
               Grind35g45.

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

Lemma CASCADE67bv : forall w,
  hsteps (HB [170513; 99576; 13612; 2517; 264; 35; 20; 0] 29949 1 3 (repeat (1, 2) 441376 ++ (1393066, 2) :: (1, 1) :: repeat (1, 2) 5865860 ++ (18329192, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)
         (HB [170513; 99576; 13612; 2517; 264; 35; 20; 0] 471325 1 882755 ((1393066, 2) :: (1, 1) :: repeat (1, 2) 5865860 ++ (18329192, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
Proof.
  intro w.
  replace 471325 with (29949 + 441376)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 882755 with (3 + 2 * 441376)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 2148: M pop12 (441376,) *)
  apply (pop12 441376 [170513; 99576; 13612; 2517; 264; 35; 20; 0] 29949 3 ((1393066, 2) :: (1, 1) :: repeat (1, 2) 5865860 ++ (18329192, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
Qed.

(* CASCADE67bw: steps 2149-2155 of the CASCADE67 chain. *)

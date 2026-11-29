(* ================================================================= *)
(* Phase 69: CASCADE69 segments CASCADE69i. *)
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
               Grind37g4.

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

Lemma CASCADE69i : forall w,
  hsteps (HB [56159; 29278; 2518; 264; 35; 20; 0] 54019 1 3 (repeat (1, 2) 224399 ++ (695005, 2) :: (1, 1) :: repeat (1, 2) 1852879 ++ (72298480, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)
         (HB [56159; 29278; 2518; 264; 35; 20; 0] 278418 1 448801 ((695005, 2) :: (1, 1) :: repeat (1, 2) 1852879 ++ (72298480, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1).
Proof.
  intro w.
  replace 278418 with (54019 + 224399)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 448801 with (3 + 2 * 224399)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 222: M pop12 (224399,) *)
  apply (pop12 224399 [56159; 29278; 2518; 264; 35; 20; 0] 54019 3 ((695005, 2) :: (1, 1) :: repeat (1, 2) 1852879 ++ (72298480, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
Qed.

(* CASCADE69j: steps 223-228 of the CASCADE69 chain. *)

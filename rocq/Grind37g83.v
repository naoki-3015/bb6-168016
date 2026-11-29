(* ================================================================= *)
(* Phase 69: CASCADE69 segments CASCADE69ed. *)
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
               Grind37g82.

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

Lemma CASCADE69ed : forall w,
  hsteps (HB [25331; 2255; 93; 50; 14; 5] 50500 1 56223 (repeat (1, 2) 148471 ++ (409052, 2) :: (1, 1) :: repeat (1, 2) 1232045 ++ (4606493, 2) :: (1, 1) :: repeat (1, 2) 9809512 ++ (16598501, 2) :: (1, 1) :: repeat (1, 2) 100894934 ++ (93320206, 2) :: (1, 1) :: repeat (1, 2) 668654504 ++ (2805362104, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)
         (HB [25331; 2255; 93; 50; 14; 5] 198971 1 353165 ((409052, 2) :: (1, 1) :: repeat (1, 2) 1232045 ++ (4606493, 2) :: (1, 1) :: repeat (1, 2) 9809512 ++ (16598501, 2) :: (1, 1) :: repeat (1, 2) 100894934 ++ (93320206, 2) :: (1, 1) :: repeat (1, 2) 668654504 ++ (2805362104, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1).
Proof.
  intro w.
  replace 198971 with (50500 + 148471)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 353165 with (56223 + 2 * 148471)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 3849: M pop12 (148471,) *)
  apply (pop12 148471 [25331; 2255; 93; 50; 14; 5] 50500 56223 ((409052, 2) :: (1, 1) :: repeat (1, 2) 1232045 ++ (4606493, 2) :: (1, 1) :: repeat (1, 2) 9809512 ++ (16598501, 2) :: (1, 1) :: repeat (1, 2) 100894934 ++ (93320206, 2) :: (1, 1) :: repeat (1, 2) 668654504 ++ (2805362104, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
Qed.

(* CASCADE69ee: steps 3850-3856 of the CASCADE69 chain. *)

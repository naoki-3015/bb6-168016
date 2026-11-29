(* ================================================================= *)
(* Phase 69: CASCADE69 segments CASCADE69eb. *)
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
               Grind37s Grind37g80.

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

Lemma CASCADE69eb : forall w,
  hsteps (HB [1232045; 705996; 148471; 97865; 20821; 12911; 2027; 453; 228; 93; 50; 14; 5] 2165831 1 3 (repeat (1, 2) 4904754 ++ (36217527, 2) :: (1, 1) :: repeat (1, 2) 100894934 ++ (93320206, 2) :: (1, 1) :: repeat (1, 2) 668654504 ++ (2805362104, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)
         (HB [1232045; 705996; 148471; 97865; 20821; 12911; 2027; 453; 228; 93; 50; 14; 5] 7070585 1 9809511 ((36217527, 2) :: (1, 1) :: repeat (1, 2) 100894934 ++ (93320206, 2) :: (1, 1) :: repeat (1, 2) 668654504 ++ (2805362104, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1).
Proof.
  intro w.
  rewrite S69reb1.
  rewrite S69reb2.
  (* step 3801: M pop12 (4904754,) *)
  apply (pop12 4904754 [1232045; 705996; 148471; 97865; 20821; 12911; 2027; 453; 228; 93; 50; 14; 5] 2165831 3 ((36217527, 2) :: (1, 1) :: repeat (1, 2) 100894934 ++ (93320206, 2) :: (1, 1) :: repeat (1, 2) 668654504 ++ (2805362104, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); exact S69reb3.
Qed.

(* CASCADE69ec: steps 3802-3848 of the CASCADE69 chain. *)

(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78oe. *)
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
               Grind46g252.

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

Lemma CASCADE78oe : forall w,
  hsteps (HB [76435; 46658; 5701; 1071; 589; 151; 77; 35; 20; 0] 42685 1 3 (repeat (1, 2) 959885 ++ (3626026, 2) :: (1, 1) :: repeat (1, 2) 9331663 ++ (62938596, 2) :: (1, 1) :: repeat (1, 2) 129539661 ++ (445833799, 2) :: (1, 1) :: repeat (1, 2) 977604951 ++ (1412820269, 2) :: (1, 1) :: repeat (1, 2) 18488212660 ++ (104646539471, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [76435; 46658; 5701; 1071; 589; 151; 77; 35; 20; 0] 1002570 1 1919773 ((3626026, 2) :: (1, 1) :: repeat (1, 2) 9331663 ++ (62938596, 2) :: (1, 1) :: repeat (1, 2) 129539661 ++ (445833799, 2) :: (1, 1) :: repeat (1, 2) 977604951 ++ (1412820269, 2) :: (1, 1) :: repeat (1, 2) 18488212660 ++ (104646539471, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 1002570 with (42685 + 959885)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 1919773 with (3 + 2 * 959885)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 10488: M pop12 (959885,) *)
  apply (pop12 959885 [76435; 46658; 5701; 1071; 589; 151; 77; 35; 20; 0] 42685 3 ((3626026, 2) :: (1, 1) :: repeat (1, 2) 9331663 ++ (62938596, 2) :: (1, 1) :: repeat (1, 2) 129539661 ++ (445833799, 2) :: (1, 1) :: repeat (1, 2) 977604951 ++ (1412820269, 2) :: (1, 1) :: repeat (1, 2) 18488212660 ++ (104646539471, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78of: steps 10489-10495 of the CASCADE78 chain. *)

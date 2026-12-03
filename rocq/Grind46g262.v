(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78ou. *)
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
               Grind46g261.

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

Lemma CASCADE78ou : forall w,
  hsteps (HB [75625; 10176; 852; 125; 19; 0] 119854 1 77033 (repeat (1, 2) 305751 ++ (1852216, 2) :: (1, 1) :: repeat (1, 2) 3839550 ++ (1439038, 2) :: (1, 1) :: repeat (1, 2) 18663330 ++ (25611934, 2) :: (1, 1) :: repeat (1, 2) 129539661 ++ (445833799, 2) :: (1, 1) :: repeat (1, 2) 977604951 ++ (1412820269, 2) :: (1, 1) :: repeat (1, 2) 18488212660 ++ (104646539471, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [75625; 10176; 852; 125; 19; 0] 425605 1 688535 ((1852216, 2) :: (1, 1) :: repeat (1, 2) 3839550 ++ (1439038, 2) :: (1, 1) :: repeat (1, 2) 18663330 ++ (25611934, 2) :: (1, 1) :: repeat (1, 2) 129539661 ++ (445833799, 2) :: (1, 1) :: repeat (1, 2) 977604951 ++ (1412820269, 2) :: (1, 1) :: repeat (1, 2) 18488212660 ++ (104646539471, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 425605 with (119854 + 305751)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 688535 with (77033 + 2 * 305751)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 11030: M pop12 (305751,) *)
  apply (pop12 305751 [75625; 10176; 852; 125; 19; 0] 119854 77033 ((1852216, 2) :: (1, 1) :: repeat (1, 2) 3839550 ++ (1439038, 2) :: (1, 1) :: repeat (1, 2) 18663330 ++ (25611934, 2) :: (1, 1) :: repeat (1, 2) 129539661 ++ (445833799, 2) :: (1, 1) :: repeat (1, 2) 977604951 ++ (1412820269, 2) :: (1, 1) :: repeat (1, 2) 18488212660 ++ (104646539471, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78ov: steps 11031-11086 of the CASCADE78 chain. *)

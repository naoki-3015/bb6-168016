(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78m. *)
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
               Grind46e1049 Grind46e872 Grind46g7.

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

Lemma CASCADE78m : forall w,
  hsteps (HB [1989529; 338872; 57839; 28964; 2388; 279; 75; 41; 14; 5] 3148647 1 2388970 ((1, 1) :: repeat (1, 2) 10530727 ++ (32303701, 2) :: (1, 1) :: repeat (1, 2) 738785132 ++ (58133352729, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [1989529; 338872; 57839; 28964; 2388; 279; 75; 41; 14; 5] 3148648 1 2388971 (repeat (1, 2) 10530727 ++ (32303701, 2) :: (1, 1) :: repeat (1, 2) 738785132 ++ (58133352729, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  (* step 281: P POP *)
  rewrite NUM78X54.
  rewrite NUM78X55.
  apply (sPOP1 [1989529; 338872; 57839; 28964; 2388; 279; 75; 41; 14; 5] 3148647 2388970 (repeat (1, 2) 10530727 ++ (32303701, 2) :: (1, 1) :: repeat (1, 2) 738785132 ++ (58133352729, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78n: steps 282-282 of the CASCADE78 chain. *)

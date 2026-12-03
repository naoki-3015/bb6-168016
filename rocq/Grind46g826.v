(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78awe. *)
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
               Grind46e239 Grind46e871 Grind46g825.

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

Lemma CASCADE78awe : forall w,
  hsteps (HB [10106216237377; 2233776158023; 1436775402621; 241220104986; 57312779671; 31696360192; 3093764430; 428538070; 103525467; 55903909; 14145339; 8464461; 1652227; 1008179; 138633; 87682; 15090; 2233; 1376; 163; 73; 48; 5] 15677600114447 1 2935927024186 ((1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [10106216237377; 2233776158023; 1436775402621; 241220104986; 57312779671; 31696360192; 3093764430; 428538070; 103525467; 55903909; 14145339; 8464461; 1652227; 1008179; 138633; 87682; 15090; 2233; 1376; 163; 73; 48; 5] 15677600114448 1 2935927024187 (repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  (* step 33752: P POP *)
  rewrite NUM78X4732.
  rewrite NUM78X4733.
  apply (sPOP1 [10106216237377; 2233776158023; 1436775402621; 241220104986; 57312779671; 31696360192; 3093764430; 428538070; 103525467; 55903909; 14145339; 8464461; 1652227; 1008179; 138633; 87682; 15090; 2233; 1376; 163; 73; 48; 5] 15677600114447 2935927024186 (repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78awf: steps 33753-33753 of the CASCADE78 chain. *)

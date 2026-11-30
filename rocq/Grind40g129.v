(* ================================================================= *)
(* Phase 72: CASCADE72 segments CASCADE72gq. *)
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
               Grind40s Grind40g128.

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

Lemma CASCADE72gq : forall w,
  hsteps (HB [11147023757; 7973379958; 1295411150; 97572066; 10019335; 300567; 192232; 27605; 5645; 2904; 285; 44; 20] 10840418229 1 3 (repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1)
         (HB [11147023757; 7973379958; 1295411150; 97572066; 10019335; 300567; 192232; 27605; 5645; 2904; 285; 44; 20] 63305312354 1 104929788253 ((216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1).
Proof.
  intro w.
  rewrite S72rgq1.
  rewrite S72rgq2.
  (* step 5201: M pop12 (52464894125,) *)
  apply (pop12 52464894125 [11147023757; 7973379958; 1295411150; 97572066; 10019335; 300567; 192232; 27605; 5645; 2904; 285; 44; 20] 10840418229 3 ((216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1); exact S72rgq3.
Qed.

(* CASCADE72gr: steps 5202-5225 of the CASCADE72 chain. *)

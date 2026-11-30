(* ================================================================= *)
(* Phase 72: CASCADE72 segments CASCADE72gp. *)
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
               Grind40e208 Grind40e209 Grind40e210 Grind40e211 Grind40e213 Grind40e214 Grind40e216 Grind40e217 Grind40e218 Grind40e219 Grind40e220 Grind40e221 Grind40e222 Grind40m10 Grind40m12 Grind40m8 Grind40g127.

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

Lemma CASCADE72gp : forall w,
  hsteps (HB [1295411150; 97572066; 10019335; 300567; 192232; 27605; 5645; 2904; 285; 44; 20] 7973379958 1 11147023757 ((10840418230, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1)
         (HB [11147023757; 7973379958; 1295411150; 97572066; 10019335; 300567; 192232; 27605; 5645; 2904; 285; 44; 20] 10840418229 1 3 (repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1).
Proof.
  intro w.
  (* step 5194: sTUP *)
  apply (hsteps_trans _ (HC [1295411150; 97572066; 10019335; 300567; 192232; 27605; 5645; 2904; 285; 44; 20] 7973379958 11147023756 2 ((10840418228, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1)).
  {
    rewrite NUM72X728.
    rewrite NUM72X729.
    apply (sTUP [1295411150; 97572066; 10019335; 300567; 192232; 27605; 5645; 2904; 285; 44; 20] 7973379958 11147023757 10840418230 2 ((1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1); closearith.
  }
  (* step 5195: hGRIND_even 5573511876 *)
  apply (hsteps_trans _ (HB [1295411150; 97572066; 10019335; 300567; 192232; 27605; 5645; 2904; 285; 44; 20] 7973379957 1 11147023756 ((2, 2) :: (10840418228, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1)).
  {
    rewrite NUM72X730.
    rewrite NUM72X731.
    apply (hGRIND_even 5573511876 [1295411150; 97572066; 10019335; 300567; 192232; 27605; 5645; 2904; 285; 44; 20] 7973379957 ((10840418228, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1); [exact P72u5195 | exact P72s5195].
  }
  (* step 5196: P TUP2_1 *)
  apply (hsteps_trans _ (HC [7973379958; 1295411150; 97572066; 10019335; 300567; 192232; 27605; 5645; 2904; 285; 44; 20] 11147023756 1 2 ((10840418226, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1)).
  {
    rewrite NUM72X732.
    rewrite NUM72X733.
    rewrite NUM72X734.
    apply (sTUP2_1 [1295411150; 97572066; 10019335; 300567; 192232; 27605; 5645; 2904; 285; 44; 20] 7973379957 11147023755 10840418228 ((1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1); closearith.
  }
  (* step 5197: P TDN *)
  apply (hsteps_trans _ (HB [7973379958; 1295411150; 97572066; 10019335; 300567; 192232; 27605; 5645; 2904; 285; 44; 20] 11147023756 1 4 ((10840418226, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1)).
  {
    apply (sTDN [7973379958; 1295411150; 97572066; 10019335; 300567; 192232; 27605; 5645; 2904; 285; 44; 20] 11147023756 ((10840418226, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1).
  }
  (* step 5198: sTUP *)
  apply (hsteps_trans _ (HC [7973379958; 1295411150; 97572066; 10019335; 300567; 192232; 27605; 5645; 2904; 285; 44; 20] 11147023756 3 2 ((10840418224, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1)).
  {
    rewrite NUM72X735.
    apply (sTUP [7973379958; 1295411150; 97572066; 10019335; 300567; 192232; 27605; 5645; 2904; 285; 44; 20] 11147023756 4 10840418226 2 ((1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1); closearith.
  }
  (* step 5199: CLEANG_even 5420209111 *)
  apply (hsteps_trans _ (HB [7973379958; 1295411150; 97572066; 10019335; 300567; 192232; 27605; 5645; 2904; 285; 44; 20] 11147023756 1 10840418228 ((2, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1)).
  {
    rewrite NUM72X736.
    rewrite NUM72X737.
    apply (CLEANG_even 5420209111 [7973379958; 1295411150; 97572066; 10019335; 300567; 192232; 27605; 5645; 2904; 285; 44; 20] 11147023756 ((1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1); exact P72s5199.
  }
  (* step 5200: P TRANS2_1 *)
  rewrite NUM72X738.
  rewrite NUM72X739.
  rewrite NUM72X740.
  apply (sTRANS2_1 [7973379958; 1295411150; 97572066; 10019335; 300567; 192232; 27605; 5645; 2904; 285; 44; 20] 11147023756 10840418227 1 (repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1); closearith.
Qed.

(* CASCADE72gq: steps 5201-5201 of the CASCADE72 chain. *)

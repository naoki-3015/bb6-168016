Require Import Arith Lia.
Require Import Grind35h.
Lemma P67s3726 : 149882268 <= 194603523.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P67s442 : 15555584 <= 15885226.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.

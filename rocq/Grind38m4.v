Require Import Arith Lia.
Require Import Grind38h.
Lemma P70s3224 : 2123759810 + 2 <= 5999631984.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.

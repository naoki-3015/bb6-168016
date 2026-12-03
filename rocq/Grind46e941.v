Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 862). *)
Lemma NUM78X588 : 110958358 = 110958360 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

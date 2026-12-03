Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 646). *)
Lemma NUM78X1217 : 345650304 = 2 * 64769827 + 216110650.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

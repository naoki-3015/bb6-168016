Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1080). *)
Lemma NUM78X3352 : 46773532 = 2 * 23386765 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1076). *)
Lemma NUM78X3353 : 46773536 = 2 * 23386765 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

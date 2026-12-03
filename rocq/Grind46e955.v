Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 875). *)
Lemma NUM78X3185 : 105684736 = 2 * 9048322 + 87588092.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

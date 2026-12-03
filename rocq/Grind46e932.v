Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 854). *)
Lemma NUM78X3172 : 113990294 = 2 * 4152776 + 105684742.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

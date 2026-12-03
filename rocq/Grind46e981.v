Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 899). *)
Lemma NUM78X751 : 95402474 = 2 * 47701234 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

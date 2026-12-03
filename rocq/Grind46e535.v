Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 497). *)
Lemma NUM78X3153 : 840830598 = 2 * 420415295 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

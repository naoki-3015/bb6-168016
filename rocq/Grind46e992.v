Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 908). *)
Lemma NUM78X3273 : 87588088 = 87588090 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

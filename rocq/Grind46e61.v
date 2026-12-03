Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1052). *)
Lemma NUM78X2531 : 51002303 = 51002305 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

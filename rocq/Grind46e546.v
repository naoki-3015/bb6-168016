Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 506). *)
Lemma NUM78X2306 : 808834706 = 2 * 404417349 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

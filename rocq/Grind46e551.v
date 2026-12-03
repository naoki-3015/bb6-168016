Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 510). *)
Lemma NUM78X2305 : 808834701 = 2 * 404417349 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

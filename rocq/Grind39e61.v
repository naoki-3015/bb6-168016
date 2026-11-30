Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 64). *)
Lemma NUM71X140 : 79000138 = 2 * 39500065 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 343). *)
Lemma NUM75X97 : 142729558 = 2 * 8289448 + 126150662.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

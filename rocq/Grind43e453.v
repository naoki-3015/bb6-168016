Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 506). *)
Lemma NUM75X1055 : 52587382 = 2 * 26293687 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 510). *)
Lemma NUM75X1054 : 52587377 = 2 * 26293687 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 231). *)
Lemma NUM72X1270 : 60732780 = 2 * 30366388 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

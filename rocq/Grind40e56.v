Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 149). *)
Lemma NUM72X1282 : 416140760 = 2 * 208070378 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

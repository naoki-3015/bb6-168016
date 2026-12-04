Require Import Arith Lia.

(* NUM79X factored numeral identities (chunk 10). *)
Lemma NUM79X17 : 32839193990454 = 2 * 16419596995226 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

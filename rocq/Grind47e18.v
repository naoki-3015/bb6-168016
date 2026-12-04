Require Import Arith Lia.

(* NUM79X factored numeral identities (chunk 6). *)
Lemma NUM79X18 : 32839193990458 = 2 * 16419596995226 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

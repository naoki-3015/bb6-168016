Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 192). *)
Lemma NUM76X856 : 329246527 = 2 * 4072328 + 321101871.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

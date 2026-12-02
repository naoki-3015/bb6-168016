Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 190). *)
Lemma NUM76X854 : 329246529 = 329246531 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 251). *)
Lemma NUM76X826 : 144130123 = 144130122 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

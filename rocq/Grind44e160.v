Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 242). *)
Lemma NUM76X418 : 169607746 = S 169607745.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 149). *)
Lemma NUM76X448 : 896198671 = 896198673 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 245). *)
Lemma NUM76X412 : 169607744 = S 169607743.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

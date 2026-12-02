Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 195). *)
Lemma NUM76X868 : 321101865 = 321101867 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 224). *)
Lemma NUM76X30 : 182364134 = S 182364133.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

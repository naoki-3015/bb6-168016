Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 223). *)
Lemma NUM76X28 : 182364134 = S 182364133.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

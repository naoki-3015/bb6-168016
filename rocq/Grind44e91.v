Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 180). *)
Lemma NUM76X332 : 402043729 = S 402043728.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

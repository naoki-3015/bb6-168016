Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 846). *)
Lemma NUM78X423 : 119376738 = S 119376737.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

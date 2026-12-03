Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 837). *)
Lemma NUM78X747 : 122234775 = S 122234774.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 838). *)
Lemma NUM78X782 : 122234775 = S 122234774.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

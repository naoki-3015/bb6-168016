Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 200). *)
Lemma NUM74X777 : 115022160 = S 115022159.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

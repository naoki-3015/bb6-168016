Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 123). *)
Lemma NUM72X375 : 956335052 = 956335053 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

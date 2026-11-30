Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 122). *)
Lemma NUM72X385 : 956335054 = S 956335053.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

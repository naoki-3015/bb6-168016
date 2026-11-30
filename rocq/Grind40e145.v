Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 229). *)
Lemma NUM72X1278 : 60732782 = S 60732781.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

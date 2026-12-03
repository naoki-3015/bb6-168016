Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 810). *)
Lemma NUM78X1163 : 162437846 = S 162437845.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

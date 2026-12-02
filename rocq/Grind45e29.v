Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 35). *)
Lemma NUM77X12 : 7334756711 = 7334756710 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

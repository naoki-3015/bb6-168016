Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1055). *)
Lemma NUM78X3692 : 48945611 = S (S 48945609).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
